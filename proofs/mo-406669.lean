import OMAStatements.S_mo_406669

open OMA.S_mo_406669

namespace OMA_Helpers

def A0 : Conic := !![1,0,0;0,0,0;0,0,-1]
def B0 : Conic := !![0,0,0;0,1,0;0,0,-1]

lemma mv0 (p : Fin 2 → ℂ) (x : Fin 3 → ℂ) :
    (member A0 B0 p).mulVec x = 0 ↔ p 0 * x 0 = 0 ∧ p 1 * x 1 = 0 ∧ (p 0 + p 1) * x 2 = 0 := by
  have e : (member A0 B0 p).mulVec x = ![p 0 * x 0, p 1 * x 1, -((p 0 + p 1) * x 2)] := by
    ext i; fin_cases i <;> simp [member, A0, B0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [e]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.zero_apply,
      Matrix.head_cons, Matrix.tail_cons, neg_eq_zero] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    ext i; fin_cases i <;> simp [h0, h1, h2]

lemma ne3 (x : Fin 3 → ℂ) : x ≠ 0 ↔ ¬(x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := by
  constructor
  · rintro h ⟨a, b, c⟩
    apply h; ext i; fin_cases i <;> simp [a, b, c]
  · intro h h0; apply h; simp [h0]

lemma ne2 (x : Fin 2 → ℂ) : x ≠ 0 ↔ ¬(x 0 = 0 ∧ x 1 = 0) := by
  constructor
  · rintro h ⟨a, b⟩
    apply h; ext i; fin_cases i <;> simp [a, b]
  · intro h h0; apply h; simp [h0]

lemma dA (x : Fin 3 → ℂ) : dotProduct x (A0.mulVec x) = x 0 * x 0 - x 2 * x 2 := by
  simp [A0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

lemma dB (x : Fin 3 → ℂ) : dotProduct x (B0.mulVec x) = x 1 * x 1 - x 2 * x 2 := by
  simp [B0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

def v10 : Fin 2 → ℂ := ![1, 0]
def v01 : Fin 2 → ℂ := ![0, 1]
def v1m : Fin 2 → ℂ := ![1, -1]
lemma h10 : v10 ≠ 0 := by rw [ne2]; simp [v10]
lemma h01 : v01 ≠ 0 := by rw [ne2]; simp [v01]
lemma h1m : v1m ≠ 0 := by rw [ne2]; simp [v1m]

lemma setEq : singularParameters A0 B0 =
    {Projectivization.mk ℂ v10 h10, Projectivization.mk ℂ v01 h01,
      Projectivization.mk ℂ v1m h1m} := by
  ext q
  simp only [singularParameters, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, rfl, x, hx, hk⟩
    rw [mv0] at hk
    rw [ne3] at hx
    rw [ne2] at hp
    obtain ⟨k0, k1, k2⟩ := hk
    by_cases a : p 0 = 0
    · right; left
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨p 1, ?_⟩
      ext i; fin_cases i <;> simp [v01, a]
    by_cases b : p 1 = 0
    · left
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨p 0, ?_⟩
      ext i; fin_cases i <;> simp [v10, b]
    right; right
    have x0 : x 0 = 0 := by simpa [a] using k0
    have x1 : x 1 = 0 := by simpa [b] using k1
    have x2 : x 2 ≠ 0 := fun h => hx ⟨x0, x1, h⟩
    have s : p 0 + p 1 = 0 := by simpa [x2] using k2
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨p 0, ?_⟩
    ext i; fin_cases i <;> simp [v1m]
    linear_combination -s
  · rintro (h | h | h)
    · refine ⟨v10, h10, h.symm, ![0,1,0], by rw [ne3]; simp, ?_⟩
      rw [mv0]; simp [v10]
    · refine ⟨v01, h01, h.symm, ![1,0,0], by rw [ne3]; simp, ?_⟩
      rw [mv0]; simp [v01]
    · refine ⟨v1m, h1m, h.symm, ![0,0,1], by rw [ne3]; simp, ?_⟩
      rw [mv0]; simp [v1m]

lemma card3 : (singularParameters A0 B0).ncard = 3 := by
  rw [setEq]
  apply Set.ncard_eq_three.mpr
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · rw [Ne, Projectivization.mk_eq_mk_iff']
    rintro ⟨c, hc⟩
    have := congrFun hc 0
    simp [v10, v01] at this
  · rw [Ne, Projectivization.mk_eq_mk_iff']
    rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [v10, v1m] at h0 h1
    rw [h0] at h1; norm_num at h1
  · rw [Ne, Projectivization.mk_eq_mk_iff']
    rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [v01, v1m] at h0 h1
    rw [h0] at h1; norm_num at h1

lemma lef : IsLefschetz A0 B0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Matrix.IsSymm; ext i j; fin_cases i <;> fin_cases j <;> simp [A0]
  · unfold Matrix.IsSymm; ext i j; fin_cases i <;> fin_cases j <;> simp [B0]
  · intro p hp h
    rw [ne2] at hp
    apply hp
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp [member, A0, B0] at h0 h1
    exact ⟨h0, h1⟩
  · intro x hx ha hb p hp hk
    rw [dA] at ha
    rw [dB] at hb
    rw [ne3] at hx
    rw [ne2] at hp
    rw [mv0] at hk
    obtain ⟨k0, k1, k2⟩ := hk
    by_cases x2 : x 2 = 0
    · apply hx
      refine ⟨?_, ?_, x2⟩
      · rw [x2] at ha; simpa using ha
      · rw [x2] at hb; simpa using hb
    have x0 : x 0 ≠ 0 := by
      intro h; rw [h] at ha; apply x2; simpa using ha.symm
    have x1 : x 1 ≠ 0 := by
      intro h; rw [h] at hb; apply x2; simpa using hb.symm
    apply hp
    exact ⟨by simpa [x0] using k0, by simpa [x1] using k1⟩
  · intro p hp ⟨x, hx, hk⟩
    rw [ne2] at hp
    rw [mv0] at hk
    obtain ⟨k0, k1, k2⟩ := hk
    rw [ne3] at hx
    by_cases a : p 0 = 0
    · have b : p 1 ≠ 0 := fun b => hp ⟨a, b⟩
      refine ⟨![1,0,0], by rw [ne3]; simp, fun y => ?_⟩
      rw [mv0]
      constructor
      · rintro ⟨_, y1, y2⟩
        refine ⟨y 0, ?_⟩
        have y1' : y 1 = 0 := by simpa [b] using y1
        have y2' : y 2 = 0 := by simpa [a, b] using y2
        ext i; fin_cases i <;> simp [y1', y2']
      · rintro ⟨c, rfl⟩
        simp [a]
    by_cases b : p 1 = 0
    · refine ⟨![0,1,0], by rw [ne3]; simp, fun y => ?_⟩
      rw [mv0]
      constructor
      · rintro ⟨y0, _, y2⟩
        refine ⟨y 1, ?_⟩
        have y0' : y 0 = 0 := by simpa [a] using y0
        have y2' : y 2 = 0 := by simpa [a, b] using y2
        ext i; fin_cases i <;> simp [y0', y2']
      · rintro ⟨c, rfl⟩
        simp [b]
    have x0 : x 0 = 0 := by simpa [a] using k0
    have x1 : x 1 = 0 := by simpa [b] using k1
    have x2 : x 2 ≠ 0 := fun h => hx ⟨x0, x1, h⟩
    have s : p 0 + p 1 = 0 := by simpa [x2] using k2
    refine ⟨![0,0,1], by rw [ne3]; simp, fun y => ?_⟩
    rw [mv0]
    constructor
    · rintro ⟨y0, y1, _⟩
      refine ⟨y 2, ?_⟩
      have y0' : y 0 = 0 := by simpa [a] using y0
      have y1' : y 1 = 0 := by simpa [b] using y1
      ext i; fin_cases i <;> simp [y0', y1']
    · rintro ⟨c, rfl⟩
      simp [s]
  · rw [setEq]
    exact Set.toFinite _

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406669.main) := by
  intro h
  have := h _ _ OMA_Helpers.lef
  rw [OMA_Helpers.card3] at this
  exact absurd this (by decide)
