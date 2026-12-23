import OMAStatements.S_mo_327313

namespace OMA.Helper327313
open OMA.S_mo_327313

def pd (g : ℕ) : PantsDecomp g where
  cuff p i := ⟨(3 * p.1 + i.1) / 2, by have := p.2; have := i.2; omega⟩
  adj k := ((⟨2 * k.1 / 3, by have := k.2; omega⟩, ⟨2 * k.1 % 3, by omega⟩),
    (⟨(2 * k.1 + 1) / 3, by have := k.2; omega⟩, ⟨(2 * k.1 + 1) % 3, by omega⟩))
  adj_ne k := by
    intro h
    simp only [Prod.ext_iff, Fin.ext_iff] at h
    omega
  adj_cuff_fst k := by
    apply Fin.ext
    simp only
    omega
  adj_cuff_snd k := by
    apply Fin.ext
    simp only
    omega
  cuff_mem_adj p i := by
    by_cases h : (3 * p.1 + i.1) % 2 = 0
    · left
      simp only [Prod.ext_iff, Fin.ext_iff]
      omega
    · right
      simp only [Prod.ext_iff, Fin.ext_iff]
      omega

lemma d0 {g : ℕ} (P : PantsDecomp g) (x : DTCurve P) (k : Fin (3 * g - 3))
    (idx : Fin (9 * g - 9)) (h : idx.1 = 3 * k.1) : dtIntersect P x idx = x.m k := by
  obtain ⟨i, hi⟩ := idx
  simp only at h
  subst h
  have e1 : 3 * k.1 % 3 = 0 := by omega
  have e2 : 3 * k.1 / 3 = k.1 := by omega
  simp only [dtIntersect, e1, e2]

lemma d1 {g : ℕ} (P : PantsDecomp g) (x : DTCurve P) (k : Fin (3 * g - 3))
    (idx : Fin (9 * g - 9)) (h : idx.1 = 3 * k.1 + 1) : dtIntersect P x idx =
      dualCoeff P k * (x.t k).natAbs + returnOffset P x.m k := by
  obtain ⟨i, hi⟩ := idx
  simp only at h
  subst h
  have e1 : (3 * k.1 + 1) % 3 = 1 := by omega
  have e2 : (3 * k.1 + 1) / 3 = k.1 := by omega
  simp only [dtIntersect, e1, e2]

lemma d2 {g : ℕ} (P : PantsDecomp g) (x : DTCurve P) (k : Fin (3 * g - 3))
    (idx : Fin (9 * g - 9)) (h : idx.1 = 3 * k.1 + 2) : dtIntersect P x idx =
      dualCoeff P k * (x.t k - (x.m k : ℤ)).natAbs + returnOffset P x.m k := by
  obtain ⟨i, hi⟩ := idx
  simp only at h
  subst h
  have e1 : (3 * k.1 + 2) % 3 = 2 := by omega
  have e2 : (3 * k.1 + 2) / 3 = k.1 := by omega
  simp only [dtIntersect, e1, e2]

lemma dc_pos {g : ℕ} (P : PantsDecomp g) (k : Fin (3 * g - 3)) : 0 < dualCoeff P k := by
  unfold dualCoeff; split <;> omega

end OMA.Helper327313

open OMA.S_mo_327313 OMA.Helper327313 in
theorem OMA.solution : type_of% @OMA.S_mo_327313.main := by
  refine ⟨fun g _ => ⟨pd g⟩, ?_, ?_, ?_⟩
  · intro g hg P x y hxy
    have hm : ∀ k, x.m k = y.m k := by
      intro k
      have := congrFun hxy ⟨3 * k.1, by omega⟩
      simp only at this
      rwa [d0 P x k _ rfl, d0 P y k _ rfl] at this
    have hm' : x.m = y.m := funext hm
    have ht : ∀ k, x.t k = y.t k := by
      intro k
      have h1 := congrFun hxy ⟨3 * k.1 + 1, by omega⟩
      have h2 := congrFun hxy ⟨3 * k.1 + 2, by omega⟩
      simp only at h1 h2
      rw [d1 P x k _ rfl, d1 P y k _ rfl, hm'] at h1
      rw [d2 P x k _ rfl, d2 P y k _ rfl, hm'] at h2
      have hp := dc_pos P k
      have a1 : (x.t k).natAbs = (y.t k).natAbs :=
        Nat.eq_of_mul_eq_mul_left hp (by omega)
      have a2 : (x.t k - (y.m k : ℤ)).natAbs = (y.t k - (y.m k : ℤ)).natAbs :=
        Nat.eq_of_mul_eq_mul_left hp (by omega)
      have tx := x.twist_nonneg k
      have ty := y.twist_nonneg k
      rw [hm k] at tx
      omega
    cases x; cases y
    simp only at hm' ht
    subst hm'
    have : _ := funext ht
    subst this
    rfl
  · intro g hg P x k
    refine ⟨?_, ?_⟩
    · rw [d2 P x k _ rfl, d1 P _ k _ rfl]
      simp [dehnTwistInv]
    · intro j
      rw [d0 P _ j _ rfl, d0 P _ j _ rfl]
      rfl
  · intro g hg P
    refine ⟨?_, ?_⟩
    · intro hinj
      let x : DTCurve P := ⟨fun _ => 0, fun _ => 0, fun _ _ => le_refl _, fun _ => ⟨0, rfl⟩⟩
      let y : DTCurve P := ⟨fun _ => 0, fun _ => 1, fun _ _ => by norm_num, fun _ => ⟨0, rfl⟩⟩
      have := @hinj x y (by
        funext k
        simp only
        rw [d0 P x k _ rfl, d0 P y k _ rfl])
      have := congrArg (fun z => z.t ⟨0, by omega⟩) this
      simp [x, y] at this
    · intro hinj
      let x : DTCurve P := ⟨fun _ => 2, fun _ => 1, fun _ h => by simp at h, fun _ => ⟨3, rfl⟩⟩
      let y : DTCurve P := ⟨fun _ => 2, fun _ => -1, fun _ h => by simp at h, fun _ => ⟨3, rfl⟩⟩
      have := @hinj x y (by
        funext idx
        have hidx := idx.2
        let j : Fin (3 * g - 3) := ⟨idx.1 / 2, by omega⟩
        rcases Nat.mod_two_eq_zero_or_one idx.1 with h | h
        · simp only
          rw [d0 P x j _ (by simp [j, h]), d0 P y j _ (by simp [j, h])]
        · simp only
          rw [d1 P x j _ (by simp [j, h]), d1 P y j _ (by simp [j, h])]
          rfl)
      have := congrArg (fun z => z.t ⟨0, by omega⟩) this
      simp [x, y] at this
